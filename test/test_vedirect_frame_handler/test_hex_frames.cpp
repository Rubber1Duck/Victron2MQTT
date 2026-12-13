#include "Arduino.h"
#include "../../src/VeDirectFrameHandler.h"

#include <cassert>
#include <string>
#include <vector>

uint32_t millis() { return 0; }
void writeLog(const char *, ...) {}

static void feed(VeDirectFrameHandler &handler, const std::string &data)
{
	for (unsigned char byte : data)
		handler.rxData(byte);
}

int main()
{
	VeDirectFrameHandler handler;
	std::vector<std::string> frames;
	handler.setHexFrameCallback([&frames](const char *frame, size_t length) {
		frames.emplace_back(frame, length);
	});

	feed(handler, ":7001000C80076\n");
	feed(handler, ":7FF0F00A1138C\r\n");
	assert(frames.size() == 2);
	assert(frames[0] == ":7001000C80076");
	assert(frames[1] == ":7FF0F00A1138C");

	feed(handler, ":" + std::string(80, 'A') + "\n:7001000C80076\n");
	assert(frames.size() == 3);
	assert(frames[2] == ":7001000C80076");

	unsigned textFrames = 0;
	handler.callback([&textFrames]() { textFrames++; });
	std::string text = "\r\nPID\t0xA389\r\nChecksum\t";
	uint8_t checksum = 0;
	for (unsigned char byte : text)
		checksum += byte;
	text.push_back((char)(uint8_t)(0 - checksum));
	feed(handler, text);
	assert(textFrames == 1);
	assert(std::strcmp(handler.veName[0], "PID") == 0);
	assert(std::strcmp(handler.veValue[0], "0XA389") == 0);
}
